-- Prove2me | Theorems.hex_a8.hex_18.Thm_Formalism_MainNotions_LatticeVariant_Pack_proj_f
-- name    : Formalism.MainNotions.LatticeVariant.Pack.proj_f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:14:19.336234+00:00
-- url     : https://prove2.me/theorems/a8182716-93db-4986-bb6b-ed0b2316793d
-- title:
--   Pack: proj f
-- statement:
--   The Pack construction uses the proj f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1475-L1506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1475-L1506

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
variable (es : Fin n ≃ ↥p.S)

theorem Formalism.MainNotions.LatticeVariant.Pack.proj_f (hF : FrobEx N) (h12 : AugmentationCompatibility Y) (hi : X.NonzeroIndexPlace i) (hj : j ∈ Finset.Icc 1 D.R.m) (M : ℕ) (Q'' Q : Finset (PlE D.host)) (hs : Q'' ⊆ Q)
    (hQ : AdmQ Y i Q M) (hQ'' : ConjCl Q'') (hl : ∀ a ∈ p.S, Disjoint Q (Y.lev i j b a)) :
    AdmQ Y i Q'' M ∧ ∃ ops : List (Op N), 2 * ops.length = (Q \ Q'').card ∧
      (∀ o ∈ ops, o.1 ∈ Q \ Q'' ∧ (o.2.1 = 1 ∨ o.2.1 = -1) ∧ IsFrob (N.plOm.1 o.1) (normV o.1) o.2.2) ∧
      projA i hs M (p.f β es Q M) =
        (ops.map fun o => (p.Pm β (LamO X i Q'' M) o.1 (grp i Q'' M (gam Y i Q'' M o))).det).prod *
          p.f β es Q'' M := by sorry
