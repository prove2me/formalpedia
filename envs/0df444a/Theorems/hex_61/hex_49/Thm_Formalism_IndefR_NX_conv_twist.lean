-- Prove2me | Theorems.hex_61.hex_49.Thm_Formalism_IndefR_NX_conv_twist
-- name    : Formalism.IndefR.NX.conv_twist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:09:54.745723+00:00
-- url     : https://prove2.me/theorems/61499a34-2a57-518e-bdce-e5d92e8af7ce
-- title:
--   NX: conv twist
-- statement:
--   The NX construction uses the conv twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L98-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L98-L116

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {H : Type} [Group H] {k : Type} [CommRing k]

theorem Formalism.IndefR.NX.conv_twist {KH : Subgroup H} (hK : IsCommensurated KH) (χ : H →* k) {f₁ : H → k} (hf₁ : f₁ ∈ Hecke k KH)
    (f₂ : H → k) : conv KH (twist χ f₁) (twist χ f₂) = twist χ (conv KH f₁ f₂) := by sorry
