-- Prove2me | Theorems.hex_65.hex_57.Thm_GlobalTheory_Mem_R3_DefLatBC_map_baseChange
-- name    : GlobalTheory.Mem.R3.DefLatBC.map_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:25.65515+00:00
-- url     : https://prove2.me/theorems/6557b78b-59b7-5c83-a444-873e354eee83
-- title:
--   Def Lat BC: map base Change
-- statement:
--   The Def Lat BC construction uses the map base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L136-L148

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K']

theorem GlobalTheory.Mem.R3.DefLatBC.map_baseChange (φ : K →+* K') {R R' : Type} [CommRing R] [CommRing R'] [Algebra R K] [Algebra R' K']
    {n n' d d' : ℕ} (C : Matrix (Fin n') (Fin n) K') (A : Matrix (Fin d') (Fin d) K')
    (L : Matrix (Fin d) (Fin n) K) (L' : Matrix (Fin d') (Fin n') K') (hL : L' * C = A * L.map φ)
    (N : Submodule R (Fin n → K)) :
    (Submodule.span R' ((fun x : Fin n → K => C *ᵥ (fun k => φ (x k))) '' (N : Set (Fin n → K)))).map
        ((Matrix.mulVecLin L').restrictScalars R') =
      Submodule.span R' ((fun x : Fin d → K => A *ᵥ (fun k => φ (x k))) ''
        (N.map ((Matrix.mulVecLin L).restrictScalars R) : Set (Fin d → K))) := by sorry
