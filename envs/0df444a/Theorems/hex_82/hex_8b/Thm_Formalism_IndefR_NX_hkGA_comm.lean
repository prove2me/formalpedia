-- Prove2me | Theorems.hex_82.hex_8b.Thm_Formalism_IndefR_NX_hkGA_comm
-- name    : Formalism.IndefR.NX.hkGA_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:09:56.050734+00:00
-- url     : https://prove2.me/theorems/828b5b61-48bd-5252-b039-a6d3cd2ca919
-- title:
--   NX: hk GA comm
-- statement:
--   The NX construction uses the hk GA comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L313-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean#L313-L319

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.NX.hkGA_comm {V : HSp D} {K : Set (GA D V)} (S : SplitEmb V K) {v v' : HeightOneSpectrum (𝓞 D.host.F)}
    {f : GL (Fin V.rank) (v.adicCompletion D.host.F) → ℂ} {f' : GL (Fin V.rank) (v'.adicCompletion D.host.F) → ℂ}
    (hf : f ∈ Hecke ℂ (Kv v V.rank)) (hf' : f' ∈ Hecke ℂ (Kv v' V.rank)) {φ : GA D V → ℂ} (hφ : RightInv K φ) :
    hkGA S v f (hkGA S v' f' φ) = hkGA S v' f' (hkGA S v f φ) := by sorry
