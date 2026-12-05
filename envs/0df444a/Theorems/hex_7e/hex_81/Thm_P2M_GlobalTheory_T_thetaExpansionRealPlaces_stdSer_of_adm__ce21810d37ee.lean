-- Prove2me | Theorems.hex_7e.hex_81.Thm_P2M_GlobalTheory_T_thetaExpansionRealPlaces_stdSer_of_adm__ce21810d37ee
-- name    : P2M_GlobalTheory_T_thetaExpansionRealPlaces_stdSer_of_adm__ce21810d37ee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:43:31.166484+00:00
-- url     : https://prove2.me/theorems/7e81f3aa-8765-585b-9299-c3c95cc84a80
-- title:
--   P2 M Global Theory T theta Expansion Real Places std Ser of adm  ce21810d37ee: P2 M Global Theory T theta Expansion Real Places std Ser of adm  ce21810d37ee
-- statement:
--   The P2 M Global Theory T theta Expansion Real Places std Ser of adm  ce21810d37ee construction uses the P2 M Global Theory T theta Expansion Real Places std Ser of adm  ce21810d37ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/B0StandardSeriesAdmissibleStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/B0StandardSeriesAdmissibleStatement.lean#L12-L13

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_B0StandardSeriesAdmissible
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_B0StandardSeriesAdmissibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_thetaExpansionRealPlaces_stdSer_of_adm__ce21810d37ee : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), HostAt B χ p lam → 5 ≤ p → IsResidueClassZero D p → hP D p = 0 → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E), admitted D N N' L L' → StdBases D lam L P → StdBases D lam L' P' → ∀ G, IsComb D B.tor (B.eNat χ) lam L L' G → OrbitPlaces.ThetaExpansionRealPlaces D p (stdSer D lam (fun _ => 1) P P' G) := by sorry

alias «GlobalTheory».«T».«thetaExpansionRealPlaces_stdSer_of_adm'» := P2M_GlobalTheory_T_thetaExpansionRealPlaces_stdSer_of_adm__ce21810d37ee
