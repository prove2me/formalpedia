-- Prove2me | Theorems.hex_5b.hex_f4.Thm_GlobalTheory_AutLattice_finrank_int_eq
-- name    : GlobalTheory.AutLattice.finrank_int_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:55.37165+00:00
-- url     : https://prove2.me/theorems/5bf4ebb9-28ae-56f1-9972-ed5cfe87af15
-- title:
--   Aut Lattice: finrank int eq
-- statement:
--   The Aut Lattice construction uses the finrank int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntSmulMem.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntSmulMem.lean#L25-L41

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_62.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsTer
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.AutLattice
variable {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V]
  [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]

theorem GlobalTheory.AutLattice.finrank_int_eq (L : Submodule (𝓞 E) V) (hL : Submodule.span E (L : Set V) = ⊤) :
    Module.finrank ℤ L = Module.finrank ℚ E * Module.finrank E V := by sorry
