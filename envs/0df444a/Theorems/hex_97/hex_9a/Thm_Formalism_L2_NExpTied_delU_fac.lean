-- Prove2me | Theorems.hex_97.hex_9a.Thm_Formalism_L2_NExpTied_delU_fac
-- name    : Formalism.L2.NExpTied.delU_fac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:31:32.232671+00:00
-- url     : https://prove2.me/theorems/979a5a45-303e-4a38-ba84-d23c2033cd66
-- title:
--   NExp Tied: del U fac
-- statement:
--   The NExp Tied construction uses the del U fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L325-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L325-L338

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

theorem Formalism.L2.NExpTied.delU_fac {D : D7} (T : NExpTied D) (i : D.ntw.Tw) (Q : Finset (PlE D.host)) (M : ℕ) (hQ : TWSet D i Q) :
    ∃ f : D.ntw.RCG i Q →* Multiplicative (DelQM D.host (D.ntw.l i) Q M),
      D.nexp.delU i Q M = f.comp (D.ntw.art i Q) := by sorry
