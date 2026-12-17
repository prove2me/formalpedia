-- Prove2me | Theorems.hex_cf.hex_f5.Thm_GlobalTheory_AwayFr_congAt_ratA_of_near
-- name    : GlobalTheory.AwayFr.congAt_ratA_of_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:20.538607+00:00
-- url     : https://prove2.me/theorems/cff5b6a8-120d-55ae-af8d-aaf42f994fec
-- title:
--   Away Fr: cong At rat A of near
-- statement:
--   The Away Fr construction uses the cong At rat A of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointsFramesCongrAwayFromBadPrimes.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointsFramesCongrAwayFromBadPrimes.lean#L31-L39

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_97.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtAdeleMulOfPlaceComponentEqZeroStatement
import Definitions.hex_a9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeInvOfPosDepthStatement
import Definitions.hex_ca.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBothStatement
import Definitions.hex_c3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalMatrixEntriesCongruentOneOfAdelicCongrueStatement
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCardColumnFieldPrimeToHostPrimeEqStatement
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsFramesCongrAwayFromBadPrimes
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.AwayFr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}

theorem GlobalTheory.AwayFr.congAt_ratA_of_near (v : HeightOneSpectrum (𝓞 F)) (Q : HeightOneSpectrum (𝓞 E)) (hv : Formalism.L2.Col.IsOver v Q) (n : ℕ)
    (hn : 1 ≤ n) (y y₁ : GL (Fin N) (TensorProduct F E (FiniteAdeleRing (𝓞 F) F))) (g g₁ : GL (Fin N) E)
    (h : Formalism.UG.bc (Formalism.UG.prV (E := E) v) y₁ = Formalism.UG.bc (Formalism.UG.prV (E := E) v) y)
    (hg : GlobalTheory.TwU.NearAt Q n y g) (hg₁ : GlobalTheory.TwU.NearAt Q n y₁ g₁) :
    GlobalTheory.TwU.CongAt Q n (GlobalTheory.TwU.ratA F (g⁻¹ * g₁)) := by sorry
