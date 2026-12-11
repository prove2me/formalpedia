-- Prove2me | Theorems.hex_57.hex_e3.Thm_Formalism_L2_Col_hs_core
-- name    : Formalism.L2.Col.hs_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:36:15.569597+00:00
-- url     : https://prove2.me/theorems/57e3370e-bfe8-5363-9bd0-8637943ecc7f
-- title:
--   Col: hs core
-- statement:
--   The Col construction uses the hs core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HsExtUHLast.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HsExtUHLast.lean#L52-L65

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.hs_core {V V' : Type} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V'] {N n : ℕ} (hN : N = n + 1) [NeZero N]
    (e : V ≃ₗ[E] (Fin N → E)) (e' : V' ≃ₗ[E] (Fin n → E)) (ι : V' →ₗ[E] V) (hι : ∀ x, e (ι x) = padL E n N (e' x))
    (γ M : V ≃ₗ[E] V) (S : V' ≃ₗ[E] V') (g₀ : UF E N) (s : UF E n)
    (hγ : ∀ x, e (γ x) = g₀.1 (e x)) (hM : ∀ x, e (M x) = (g₀⁻¹ * extUH hN s * g₀⁻¹⁻¹).1 (e x)) (hSs : ∀ x, e' (S x) = s.1 (e' x))
    (z : V) (p : E) (hz : e z = Pi.single (lastIdx N) p) :
    (∀ x, γ (M (γ.symm (ι x))) = ι (S x)) ∧ γ (M (γ.symm z)) = z := by sorry
