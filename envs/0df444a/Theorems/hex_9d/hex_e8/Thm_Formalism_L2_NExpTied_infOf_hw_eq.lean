-- Prove2me | Theorems.hex_9d.hex_e8.Thm_Formalism_L2_NExpTied_infOf_hw_eq
-- name    : Formalism.L2.NExpTied.infOf_hw_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:47:23.737863+00:00
-- url     : https://prove2.me/theorems/9de83579-2a3f-5d34-8de2-7ac1fb789681
-- title:
--   NExp Tied: inf Of hw eq
-- statement:
--   The NExp Tied construction uses the inf Of hw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L430-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L430-L434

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

theorem Formalism.L2.NExpTied.infOf_hw_eq {D : D7} (T T' : NExpTied D) (i : D.ntw.Tw) (j : ℕ) (b : Bool) (t : D.what₂.Tau) (hj : 1 ≤ j)
    (hjm : j ≤ D.R.m) (sh : ℂ) (hsh : D.naut.infG D.naut.etaT (embT D t) = {sh}) {lam lam' : Fin D.R.nV → ℤ}
    (h : HWAtF (cE D) (T.rhoW i j b).dual (kEmb D i b t) lam)
    (h' : HWAtF (cE D) (T'.rhoW i j b).dual (kEmb D i b t) lam') : NG.infOf lam = NG.infOf lam' := by sorry
