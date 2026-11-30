-- Prove2me | Theorems.hex_59.hex_01.Thm_Formalism_IndefR_NX_opAt_comm_diff
-- name    : Formalism.IndefR.NX.opAt_comm_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:25:06.24825+00:00
-- url     : https://prove2.me/theorems/590176ce-bba7-582e-867f-c602d236361f
-- title:
--   NX: op At comm diff
-- statement:
--   The NX construction uses the op At comm diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L64-L81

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
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]

theorem Formalism.IndefR.NX.opAt_comm_diff {H' : Type} [Group H'] {ι : H →* G} {ι' : H' →* G} {KH : Subgroup H} {KH' : Subgroup H'}
    (hK : IsCommensurated KH) (hK' : IsCommensurated KH') {f : H → k} {f' : H' → k}
    (hf : f ∈ Hecke k KH) (hf' : f' ∈ Hecke k KH') (hc : ∀ a b, ι a * ι' b = ι' b * ι a) (φ : G → W) :
    opAt ι KH f (opAt ι' KH' f' φ) = opAt ι' KH' f' (opAt ι KH f φ) := by sorry
