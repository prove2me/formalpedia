-- Prove2me | Theorems.hex_68.hex_a9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_lift_ext_b32581988a40
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_lift_ext_b32581988a40
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:06.185647+00:00
-- url     : https://prove2.me/theorems/68a960a0-18d4-599f-ba77-8068494cdf44
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr lift ext b32581988a40: P2 M Fubini Study Chow Height Formula  Adr lift ext b32581988a40
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr lift ext b32581988a40 construction uses the P2 M Fubini Study Chow Height Formula  Adr lift ext b32581988a40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L302-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L302-L311

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_lift_ext_b32581988a40 (U : X.affineOpens) {d : ℕ} (t : MvPolynomial (Fin d) R →ₐ[R] Sec s U.1)
    (ht : t.toRingHom.FormallyEtale) {T : Thick (dp0 R) s} (a b : bas s U ⟶ T)
    (h : ∀ k, a.φ (t (MvPolynomial.X k)) = b.φ (t (MvPolynomial.X k))) : a = b := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«lift_ext» := P2M_FubiniStudyChowHeightFormula__Adr_lift_ext_b32581988a40
