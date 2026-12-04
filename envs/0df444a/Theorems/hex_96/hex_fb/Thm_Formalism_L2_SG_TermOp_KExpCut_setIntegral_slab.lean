-- Prove2me | Theorems.hex_96.hex_fb.Thm_Formalism_L2_SG_TermOp_KExpCut_setIntegral_slab
-- name    : Formalism.L2.SG.TermOp.KExpCut.setIntegral_slab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:02.14125+00:00
-- url     : https://prove2.me/theorems/96fb25b4-9658-5609-ab90-c8c827936556
-- title:
--   KExp Cut: set Integral slab
-- statement:
--   The KExp Cut construction uses the set Integral slab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L568-L592
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L568-L592

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp

theorem Formalism.L2.SG.TermOp.KExpCut.setIntegral_slab (I : Formalism.MainNotions.S.AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsMulLeftInvariant]
    [SigmaFinite (Formalism.L2.SG.ProjRows.muInf I)]
    (K : Set I.Gf) (hK : MeasurableSet K) (Ω : Set I.Ginf) (a : I.Gf) (f : I.GA → ℂ)
    (hf : ∀ y : I.Ginf, ∀ k ∈ K, f (y, a * k) = f (y, a))
    (hint : IntegrableOn f (Ω ×ˢ ((a * ·) '' K)) (I.muA μf)) :
    ∫ x in Ω ×ˢ ((a * ·) '' K), f x ∂(I.muA μf) =
      (μf K).toReal • ∫ y in Ω, f (y, a) ∂(Formalism.L2.SG.ProjRows.muInf I) := by sorry
