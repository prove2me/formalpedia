-- Prove2me | Theorems.hex_a6.hex_f5.Thm_GlobalTheory_AdTh_ToKer_gram_model
-- name    : GlobalTheory.AdTh.ToKer.gram_model
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:47:08.701834+00:00
-- url     : https://prove2.me/theorems/a6f5b00c-056d-5ae7-8e3b-ed7dd62349c4
-- title:
--   To Ker: gram model
-- statement:
--   The To Ker construction uses the gram model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalFrameReadingEqConjugateDatumTheta.lean#L260-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalFrameReadingEqConjugateDatumTheta.lean#L260-L267

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemImageConjugate
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_45.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalFrameReadingEqConjugateDatumTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.ToKer
open GlobalTheory.Ker.ConjDatum
variable {D : D7} {V W : HSp D} {X : Data D.host.E W.rank}

theorem GlobalTheory.AdTh.ToKer.gram_model (hM : IsMod W rfl X) (ρ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin W.rank) ℂ) :
    FD.gram (tauE D ρ) X.Gm z = -(zᴴ * gramAt D W ρ * z)ᵀ := by sorry
