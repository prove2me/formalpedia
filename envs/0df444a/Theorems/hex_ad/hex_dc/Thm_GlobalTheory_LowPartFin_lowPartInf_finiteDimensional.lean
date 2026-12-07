-- Prove2me | Theorems.hex_ad.hex_dc.Thm_GlobalTheory_LowPartFin_lowPartInf_finiteDimensional
-- name    : GlobalTheory.LowPartFin.lowPartInf_finiteDimensional
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:13:39.997503+00:00
-- url     : https://prove2.me/theorems/addcbfa1-2fa8-5f23-99aa-43dc5bce26ad
-- title:
--   Low Part Fin: low Part Inf finite Dimensional
-- statement:
--   The Low Part Fin construction uses the low Part Inf finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigFirstMatchedRepsCompat.lean#L162-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigFirstMatchedRepsCompat.lean#L162-L172

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_da.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigFirstMatchedRepsCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LowPartFin
open GlobalTheory.RealLift

theorem GlobalTheory.LowPartFin.lowPartInf_finiteDimensional : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a')
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F b a') (Rf₁ : FinMaps F b a'),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      FiniteDimensional ℂ (lowPartInf B G.M R.p) := by sorry
