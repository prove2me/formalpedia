-- Prove2me | Theorems.hex_cc.hex_0f.Thm_GlobalTheory_RegSch_Inhab_gram_Yc
-- name    : GlobalTheory.RegSch.Inhab.gram_Yc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:12:49.651904+00:00
-- url     : https://prove2.me/theorems/cc0fba0d-78b0-5091-8104-f32c69449c9e
-- title:
--   Inhab: gram Yc
-- statement:
--   The Inhab construction uses the gram Yc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L267-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L267-L267

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable (c : Mx D T'.rank T'.rank)

theorem GlobalTheory.RegSch.Inhab.gram_Yc : adj d.jY ⬝ (gA T ⬝ (d.j0 ⬝ c)) = 0 := by sorry
