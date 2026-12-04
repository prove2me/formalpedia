-- Prove2me | Theorems.hex_5f.hex_bd.Thm_P2M_GlobalTheory_KerStd_HypCoord_fOf_fOf__dual_614e6e044903
-- name    : P2M_GlobalTheory_KerStd_HypCoord_fOf_fOf__dual_614e6e044903
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:55:40.455604+00:00
-- url     : https://prove2.me/theorems/5fbde27b-6d39-5a16-9810-f8ccb932f072
-- title:
--   P2 M Global Theory Ker Std Hyp Coord f Of f Of  dual 614e6e044903: P2 M Global Theory Ker Std Hyp Coord f Of f Of  dual 614e6e044903
-- statement:
--   The P2 M Global Theory Ker Std Hyp Coord f Of f Of  dual 614e6e044903 construction uses the P2 M Global Theory Ker Std Hyp Coord f Of f Of  dual 614e6e044903 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesDual.lean#L28-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesDual.lean#L28-L107

import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord

theorem P2M_GlobalTheory_KerStd_HypCoord_fOf_fOf__dual_614e6e044903 : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p) (om oms : Fin (nP D p / 2) → MaximalUnramifiedExtension p) (R : Finset (OrbitPlaces.Pl D)) (N N' r : ℕ) (g h : OrbitPlaces.Pl D → Fin N → Fin N' → Fin r → MaximalUnramifiedExtension p), OrbitPlaces.OrbOK D p → OrbitPlaces.IsReps D p R → TrDual (nP D p) σ om oms → (∀ z a b i, σ (g z a b i) = h (posPl D p z 1) a b i) → (∀ w z a b a₁ b₁, ∑ i, h w a b i * g z a₁ b₁ i = if w = z ∧ a = a₁ ∧ b = b₁ then 1 else 0) → ∀ e e', ∑ i, σ (fOf D p σ om R g e i) * fOf' D p σ oms R g e' i = if e = e' then 1 else 0 := by sorry

alias «GlobalTheory».«KerStd».«HypCoord».«fOf_fOf'_dual» := P2M_GlobalTheory_KerStd_HypCoord_fOf_fOf__dual_614e6e044903
