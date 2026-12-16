-- Prove2me | Theorems.hex_5a.hex_b8.Thm_GlobalTheory_LiftTrans_eq_under_of_continuous
-- name    : GlobalTheory.LiftTrans.eq_under_of_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:14:10.686561+00:00
-- url     : https://prove2.me/theorems/5ab82452-6a04-5cce-8a6d-f238961e6985
-- title:
--   Lift Trans: eq under of continuous
-- statement:
--   The Lift Trans construction uses the eq under of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalBaseChangeTransTower.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalBaseChangeTransTower.lean#L29-L39

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_3f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormVEqNormVUnderPow
import Definitions.hex_6a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LtOneOfContinuous
import Definitions.hex_6a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationTowerCompatible
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_8c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalBaseChangeTransTower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LiftTrans
open Matrix
variable {K M N : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Field N] [NumberField N]
  [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N]

theorem GlobalTheory.LiftTrans.eq_under_of_continuous {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 N)}
    (i : v.adicCompletion K →+* w.adicCompletion N) (hi : Continuous i)
    (he : ∀ x : K, i (algebraMap K _ x) = algebraMap N _ (algebraMap K N x)) : v = w.under (𝓞 K) := by sorry
