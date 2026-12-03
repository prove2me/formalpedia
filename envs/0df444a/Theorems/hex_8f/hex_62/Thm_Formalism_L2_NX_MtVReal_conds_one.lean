-- Prove2me | Theorems.hex_8f.hex_62.Thm_Formalism_L2_NX_MtVReal_conds_one
-- name    : Formalism.L2.NX.MtVReal.conds_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:39:34.792826+00:00
-- url     : https://prove2.me/theorems/8f626413-e489-47a4-a878-1760aea6e3fc
-- title:
--   Mt VReal: conds one
-- statement:
--   The Mt VReal construction uses the conds one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L342-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L342-L354

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt
open Formalism.L2.NX

theorem Formalism.L2.NX.MtVReal.conds_one {D : D7} {i : D.ntw.Tw} {j : ℕ} {b : Bool} {k : ℕ} {Q : Finset (PlE D.host)}
    {ψ : G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ} {e : ℤ} {W₀ : Type} [AddCommGroup W₀]
    [Module (FractionRing (D.ntw.O i)) W₀] {ρ₀ : Representation (FractionRing (D.ntw.O i)) (GQ D.host.E D.R.nV) W₀}
    {τ : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), (ZMod (D.host.g kv.1))ˣ →* (FractionRing (D.ntw.O i))ˣ}
    (M : MtVReal D i j b k Q ψ e W₀ ρ₀ τ) :
    (1 : GAf D.host.E D.R.nV) ∈ Umax D.host.E D.R.nV ∧
    (∀ kv, InLevG (M.sp (pG D kv)).v D.R.r (locM (M.sp (pG D kv)) (1 : GAf D.host.E D.R.nV))) ∧
    (∀ P ∈ M.QP, InParah (M.sp P).v D.R.r (locM (M.sp P) (1 : GAf D.host.E D.R.nV))) ∧
    (∀ P ∈ M.DP, InParah (M.sp P).v D.R.r (locM (M.sp P) (1 : GAf D.host.E D.R.nV))) := by sorry
