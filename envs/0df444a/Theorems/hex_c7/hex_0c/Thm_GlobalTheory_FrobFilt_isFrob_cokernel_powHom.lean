-- Prove2me | Theorems.hex_c7.hex_0c.Thm_GlobalTheory_FrobFilt_isFrob_cokernel_powHom
-- name    : GlobalTheory.FrobFilt.isFrob_cokernel_powHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:50:12.122484+00:00
-- url     : https://prove2.me/theorems/c70c2ec5-aa24-523b-8bfb-a52e376d9825
-- title:
--   Frob Filt: is Frob cokernel pow Hom
-- statement:
--   The Frob Filt construction uses the is Frob cokernel pow Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPresentationExists.lean#L191-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPresentationExists.lean#L191-L217

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_e9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagLiftExists
import Definitions.hex_27.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExists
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LB
open GlobalTheory GlobalTheory.FrobFilt
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobPow

theorem GlobalTheory.FrobFilt.isFrob_cokernel_powHom {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (p : ℕ) [Fact p.Prime] {B : GlobalTheory.Vert.Model O} {L M : LB B.X} (hL : L.IsLB) (hM : M.IsLB)
    (ψ : toMod L ⟶ toMod M) (φ : toMod M ⟶ toMod L) {g : Γ(B.X, ⊤)} (hg : IsRootOfP p g p)
    (h : φ ≫ ψ = smulHom _ g) : IsFrob p (cokernel ψ) (cokernel (powHom p hL ψ)) := by sorry
