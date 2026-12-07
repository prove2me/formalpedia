-- Prove2me | Theorems.hex_a4.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_DualHol_Coord_tinv_mul__19f0c142f815
-- name    : P2M_GlobalTheory_CompanionTheory_DualHol_Coord_tinv_mul__19f0c142f815
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:13.254959+00:00
-- url     : https://prove2.me/theorems/a4871cfa-a01d-532e-a650-97a839c58bf0
-- title:
--   P2 M Global Theory Companion Theory Dual Hol Coord tinv mul  19f0c142f815: P2 M Global Theory Companion Theory Dual Hol Coord tinv mul  19f0c142f815
-- statement:
--   The P2 M Global Theory Companion Theory Dual Hol Coord tinv mul  19f0c142f815 construction uses the P2 M Global Theory Companion Theory Dual Hol Coord tinv mul  19f0c142f815 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWhittakerIwasawaCoordinates.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWhittakerIwasawaCoordinates.lean#L48-L52

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_97.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHol GlobalTheory.CompanionTheory.DualHol.Coord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem P2M_GlobalTheory_CompanionTheory_DualHol_Coord_tinv_mul__19f0c142f815 {n : ℕ} (g h : GL (Fin n) F) : GL2LocalData.tinv (g * h) = GL2LocalData.tinv g * GL2LocalData.tinv h := by sorry

alias «GlobalTheory».«CompanionTheory».«DualHol».«Coord».«tinv_mul'» := P2M_GlobalTheory_CompanionTheory_DualHol_Coord_tinv_mul__19f0c142f815
