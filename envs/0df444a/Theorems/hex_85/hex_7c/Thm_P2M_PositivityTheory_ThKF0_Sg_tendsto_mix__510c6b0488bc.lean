-- Prove2me | Theorems.hex_85.hex_7c.Thm_P2M_PositivityTheory_ThKF0_Sg_tendsto_mix__510c6b0488bc
-- name    : P2M_PositivityTheory_ThKF0_Sg_tendsto_mix__510c6b0488bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:01.625771+00:00
-- url     : https://prove2.me/theorems/857cc831-1b7a-5227-af15-0a1fe295822c
-- title:
--   P2 M Positivity Theory Th KF0 Sg tendsto mix  510c6b0488bc: P2 M Positivity Theory Th KF0 Sg tendsto mix  510c6b0488bc
-- statement:
--   The P2 M Positivity Theory Th KF0 Sg tendsto mix  510c6b0488bc construction uses the P2 M Positivity Theory Th KF0 Sg tendsto mix  510c6b0488bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/DoubledUnitaryCharacterTrivialOfSiegel.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/DoubledUnitaryCharacterTrivialOfSiegel.lean#L179-L188

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_c1.hex_65.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianDarbouxSplitProductStatement
import Definitions.hex_84.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmAlgebraSplitInvolution
import Definitions.hex_70.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_DoubledUnitaryCharacterTrivialOfSiegel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open Filter Topology
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Sg
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.LocalGlobalChar
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_ThKF0_Sg_tendsto_mix__510c6b0488bc {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (AE F E)) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 F)) => algebraMap (AF F) (AE F E) (eps S) • M +
      (1 - algebraMap (AF F) (AE F E) (eps S)) • (1 : Matrix ι ι (AE F E))) atTop (𝓝 M) := by sorry

alias «PositivityTheory».«ThKF0».«Sg».«tendsto_mix'» := P2M_PositivityTheory_ThKF0_Sg_tendsto_mix__510c6b0488bc
