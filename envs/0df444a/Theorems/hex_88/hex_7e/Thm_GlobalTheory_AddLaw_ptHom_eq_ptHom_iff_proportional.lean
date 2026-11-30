-- Prove2me | Theorems.hex_88.hex_7e.Thm_GlobalTheory_AddLaw_ptHom_eq_ptHom_iff_proportional
-- name    : GlobalTheory.AddLaw.ptHom_eq_ptHom_iff_proportional
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:05:54.036619+00:00
-- url     : https://prove2.me/theorems/887ef6c1-1bcb-565c-b64d-1f4cccc7ee30
-- title:
--   Add Law: pt Hom eq pt Hom iff proportional
-- statement:
--   The Add Law construction uses the pt Hom eq pt Hom iff proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PtHomEqPtHomIffProportional.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PtHomEqPtHomIffProportional.lean#L10-L14

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddXYZOrChordXYZOrOriginXYZNeZero
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PtHomEqPtHomIffProportional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AddLaw
open GlobalTheory.WeierstrassCurve

theorem GlobalTheory.AddLaw.ptHom_eq_ptHom_iff_proportional (R : Type) [CommRing R] (W : WeierstrassCurve R)
    (A : Type) [CommRing A] (ρ : R →+* A) (P Q : Fin 3 → A)
    (hP : IsUnimodularSol (W.map ρ) P) (hQ : IsUnimodularSol (W.map ρ) Q) :
    ptHom W ρ P hP = ptHom W ρ Q hQ ↔ Proportional P Q := by sorry
