-- Prove2me | Theorems.hex_af.hex_9b.Thm_GlobalTheory_CompanionTheory_GE_step_integral
-- name    : GlobalTheory.CompanionTheory.GE.step_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:27:26.877309+00:00
-- url     : https://prove2.me/theorems/af9b1e42-8ab7-5e74-9b73-350581ca099f
-- title:
--   GE: step integral
-- statement:
--   The GE construction uses the step integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GrothendieckExistenceClosed.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GrothendieckExistenceClosed.lean#L22-L45

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_12.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedSystemKilledByIdealStatement
import Definitions.hex_08.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceTopIdealStatement
import Definitions.hex_00.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherianIdealIntegralOrSplitStatement
import Definitions.hex_62.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealSheafWellFoundedGtStatement
import Definitions.hex_c5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystemStatement
import Definitions.hex_43.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProductIdealStatement
import Definitions.hex_3d.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChowCoverIntegralStatement
import Definitions.hex_51.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProjectiveOpenStatement
import Definitions.hex_d8.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProperPushforwardStatement
import Definitions.hex_62.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosedAltBis
import Definitions.hex_99.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosed
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_6e.hex_34.Thm_P2M_UpperTheory_Reformulated_B_LimitOfFinite_exists_limit_of_finite__77fbe7ded2da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.step_integral {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) (hI : IsAdicComplete I A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))]
    [LocallyOfFiniteType (X ↘ Spec (.of A))] [QuasiCompact (X ↘ Spec (.of A))]
    (J : X.IdealSheafData) [IsIntegral J.subscheme]
    (IH : ∀ J' : X.IdealSheafData, J < J' → Statement I J') : Statement I J := by sorry
