-- Prove2me | Theorems.hex_7e.hex_6e.Thm_Formalism_IndefR_NX_conv_twist_comm
-- name    : Formalism.IndefR.NX.conv_twist_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:45:27.959851+00:00
-- url     : https://prove2.me/theorems/7e6ec2ad-9830-51fd-925a-9bb1b6e34c4c
-- title:
--   NX: conv twist comm
-- statement:
--   The NX construction uses the conv twist comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L118-L121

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

theorem Formalism.IndefR.NX.conv_twist_comm {KH : Subgroup H} (hK : IsCommensurated KH) (χ : H →* k) {f₁ f₂ : H → k}
    (hf₁ : f₁ ∈ Hecke k KH) (hf₂ : f₂ ∈ Hecke k KH) (hc : conv KH f₁ f₂ = conv KH f₂ f₁) :
    conv KH (twist χ f₁) (twist χ f₂) = conv KH (twist χ f₂) (twist χ f₁) := by sorry
