-- Prove2me | Theorems.hex_a5.hex_24.Thm_Formalism_IndefR_NX_hkGA_twist_KpC
-- name    : Formalism.IndefR.NX.hkGA_twist_KpC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:29:30.319997+00:00
-- url     : https://prove2.me/theorems/a52476b1-482a-59b3-8827-7f6786a65fe2
-- title:
--   NX: hk GA twist Kp C
-- statement:
--   The NX construction uses the hk GA twist Kp C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L516-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L516-L527

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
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
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.NX.hkGA_twist_KpC (hP : LevSplitP D) (V : HSp D) (N : ℕ) (T : Set (HeightOneSpectrum (𝓞 D.host.F)))
    (s : ∀ v ∈ T, SplitD D v) (hT : GoodAt V N T s) {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ T)
    {χ : GL (Fin V.rank) (v.adicCompletion D.host.F) →* ℂ} (hχ : ∀ κ ∈ Kv v V.rank, χ κ = 1)
    {α : GL (Fin V.rank) (v.adicCompletion D.host.F)} {R : Finset (GL (Fin V.rank) (v.adicCompletion D.host.F))}
    (hR : IsDCSys (Kv v V.rank) α R) {φ : GA D V → ℂ} (hφ : RightInv (Formalism.L2.NTheta.KpC V N) φ) (g : GA D V) :
    hkGA (splitEmbKpC hP V N T s hT) v (twist χ (dosetInd ℂ (Kv v V.rank) α)) φ g =
      χ α • ∑ γ ∈ R, φ (g * embV V (s v hv) γ) := by sorry
