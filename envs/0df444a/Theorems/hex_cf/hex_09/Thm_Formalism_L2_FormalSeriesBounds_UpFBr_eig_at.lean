-- Prove2me | Theorems.hex_cf.hex_09.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_eig_at
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.eig_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:30:06.700797+00:00
-- url     : https://prove2.me/theorems/cf09a084-1ba7-578c-a268-b117b1244309
-- title:
--   Up FBr: eig at
-- statement:
--   The Up FBr construction uses the eig at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrS.lean#L45-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrS.lean#L45-L117

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds ValuationFitting
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF IsLocalRing
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ} {d : ℕ} [NeZero d]
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
variable {R : Type} [CommRing R] [Algebra R C]

theorem Formalism.L2.FormalSeriesBounds.UpFBr.eig_at {Y : FBChart C V OE dd} (p : PairData Y d I) (hinj : Function.Injective (algebraMap R C))
    (hsurj : ∀ x : C, V.Ge 0 x → ∃ r : R, algebraMap R C r = x) (hR : ∀ x : R, V.Ge 0 (algebraMap R C x))
    (actR : OE → Fin dd → PS R 1 dd) (hact : ∀ a i, Y.B.A.act a i = toC (actR a i))
    (τ : OE →+* R) (g : Fin 2) (a : ZMod d) (hτ : ∀ x, algebraMap R C (τ x) = p.em g a x) :
    ∃ (s : ℕ) (W : Fin s → Fin dd → R) (e : Fin s ≃ {x : I g // p.ty g x = a}), IsEigBasis actR τ W ∧
      ∀ c i, algebraMap R C (W c i) = p.u g (e c) i := by sorry
