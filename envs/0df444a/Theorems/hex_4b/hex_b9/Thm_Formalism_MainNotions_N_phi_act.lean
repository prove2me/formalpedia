-- Prove2me | Theorems.hex_4b.hex_b9.Thm_Formalism_MainNotions_N_phi_act
-- name    : Formalism.MainNotions.N.phi_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:56.665543+00:00
-- url     : https://prove2.me/theorems/4bb93df0-d27d-580f-b353-07cd22740d4b
-- title:
--   N: phi act
-- statement:
--   The N construction uses the phi act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JointCondH0W.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JointCondH0W.lean#L61-L79

import Definitions.hex_cd.hex_03.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_InvariantsConstantConditions
import Definitions.hex_41.hex_23.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTame
import Definitions.hex_31.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ColumnH0Lengths
import Definitions.hex_eb.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointCondH0W
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open NumberField IsDedekindDomain
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.MainNotions.N.phi_act {k : ℕ} (M : Gw D.nd w →* Matrix (Fin k) (Fin k) (D.nd.O i)) (g : ↥(GK (D.nbr i w hw).Kw))
    (x : KOG (D.nd.O i) k) :
    Br.phi (D.nbr i w hw) k (actD (stdLatG (IsFractionRing.injective (D.nd.O i) (FractionRing (D.nd.O i))) M)
      (Br.ι (D.nbr i w hw) g) x) = actD (Br.lat (D.nbr i w hw) M) g (Br.phi (D.nbr i w hw) k x) := by sorry
