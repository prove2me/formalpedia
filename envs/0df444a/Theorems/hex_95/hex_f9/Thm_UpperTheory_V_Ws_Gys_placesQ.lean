-- Prove2me | Theorems.hex_95.hex_f9.Thm_UpperTheory_V_Ws_Gys_placesQ
-- name    : UpperTheory.V.Ws.Gys.placesQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:29.17095+00:00
-- url     : https://prove2.me/theorems/95f953ee-633b-574d-b6da-2a7f0941cf73
-- title:
--   Gys: places Q
-- statement:
--   The Gys construction uses the places Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/PlacesQ.lean#L44-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/PlacesQ.lean#L44-L94

import Definitions.hex_23.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_SplitPrimes
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_73.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_PlacesQ
import Theorems.hex_bd.hex_bf.Thm_UpperTheory_V_Chr_placesQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Gys.placesQ :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), D.Good → ∀ U : Subgroup (G T.F Ω), IsOpen (U : Set (G T.F Ω)) →
      Set.Infinite {v : HeightOneSpectrum (𝓞 T.F) | (∃ w : ℕ, w.Prime ∧ T.Splits w ∧ (w : 𝓞 T.F) ∈ v.asIdeal) ∧ ∀ A, IsPlaceOver A v → Dec (F := T.F) A ≤ U} := by sorry
