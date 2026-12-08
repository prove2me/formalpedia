-- Prove2me | Theorems.hex_a4.hex_ec.Thm_P2M_GlobalTheory_FlatRow_e_mul___af8e8c9c3e5c
-- name    : P2M_GlobalTheory_FlatRow_e_mul___af8e8c9c3e5c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:27:24.935587+00:00
-- url     : https://prove2.me/theorems/a4ec9077-ac4b-5ef3-ad43-74519a5564ac
-- title:
--   P2 M Global Theory Flat Row e mul   af8e8c9c3e5c: P2 M Global Theory Flat Row e mul   af8e8c9c3e5c
-- statement:
--   The P2 M Global Theory Flat Row e mul   af8e8c9c3e5c construction uses the P2 M Global Theory Flat Row e mul   af8e8c9c3e5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatBesselToFourierJacobiRowMulLaws.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatBesselToFourierJacobiRowMulLaws.lean#L19-L19

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatSchwartzLinear
import Definitions.hex_87.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatBesselToFourierJacobiRowMulLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatRow
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem P2M_GlobalTheory_FlatRow_e_mul___af8e8c9c3e5c (x : k) : p.e * p.ι x = p.ι x := by sorry

alias «GlobalTheory».«FlatRow».«e_mul_ι» := P2M_GlobalTheory_FlatRow_e_mul___af8e8c9c3e5c
