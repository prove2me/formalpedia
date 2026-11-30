-- Prove2me | Theorems.hex_70.hex_94.Thm_Formalism_IndefR_NX_opAt_eq_sum
-- name    : Formalism.IndefR.NX.opAt_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:25:06.769191+00:00
-- url     : https://prove2.me/theorems/7094f503-fa73-5b22-b35f-d35300ca66f8
-- title:
--   NX: op At eq sum
-- statement:
--   The NX construction uses the op At eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L57-L62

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

theorem Formalism.IndefR.NX.opAt_eq_sum (ι : H →* G) (KH : Subgroup H) (f : H → k) (φ : G → W) (g : G) (S : Finset (H ⧸ KH))
    (hS : ∀ x : H ⧸ KH, f x.out ≠ 0 → x ∈ S) :
    opAt ι KH f φ g = ∑ x ∈ S, f x.out • φ (g * ι x.out) := by sorry
