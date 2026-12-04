-- Prove2me | Theorems.hex_9d.hex_6d.Thm_GlobalTheory_Mem_R3_DefLatBC_idemOf_baseChange
-- name    : GlobalTheory.Mem.R3.DefLatBC.idemOf_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:10.925848+00:00
-- url     : https://prove2.me/theorems/9d6dd4a2-78b0-510c-b69f-8a5e4e7e8a5b
-- title:
--   Def Lat BC: idem Of base Change
-- statement:
--   The Def Lat BC construction uses the idem Of base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L331-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L331-L349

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
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}
variable (φ : K →+* K') (e : G ≃* G') (S : CSD K) (r : Representation K G S.Forms) (S' : CSD K') (r' : Representation K' G' S'.Forms)
  (C : Matrix (Fin S'.dim) (Fin S.dim) K') (hact : ∀ g : G, S'.actMat r' (e g) * C = C * (S.actMat r g).map φ)
include hact

theorem GlobalTheory.Mem.R3.DefLatBC.idemOf_baseChange (X : Finset (G → K)) (X' : Finset (G' → K'))
    (hX : ∀ χ' : G' → K', χ' ∈ X' ↔ ∃ χ ∈ X, χ' = fun g => φ (χ (e.symm g))) :
    S'.gaMat r' (idemOf X') * C = C * (S.gaMat r (idemOf X)).map φ := by sorry
