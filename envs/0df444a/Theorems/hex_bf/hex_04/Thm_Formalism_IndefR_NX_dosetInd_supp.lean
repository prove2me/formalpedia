-- Prove2me | Theorems.hex_bf.hex_04.Thm_Formalism_IndefR_NX_dosetInd_supp
-- name    : Formalism.IndefR.NX.dosetInd_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:25:01.645222+00:00
-- url     : https://prove2.me/theorems/bf04b54c-70a6-5d55-8887-608fd1d8b86d
-- title:
--   NX: doset Ind supp
-- statement:
--   The NX construction uses the doset Ind supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L186-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L186-L194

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

theorem Formalism.IndefR.NX.dosetInd_supp {KH : Subgroup H} [DecidableEq (H ⧸ KH)] {α : H} {R : Finset H} (hR : IsDCSys KH α R)
    (x : H ⧸ KH) (hx : dosetInd k KH α x.out ≠ 0) : x ∈ R.image (QuotientGroup.mk : H → H ⧸ KH) := by sorry
