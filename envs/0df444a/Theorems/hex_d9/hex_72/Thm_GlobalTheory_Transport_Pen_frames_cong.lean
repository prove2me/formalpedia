-- Prove2me | Theorems.hex_d9.hex_72.Thm_GlobalTheory_Transport_Pen_frames_cong
-- name    : GlobalTheory.Transport.Pen.frames_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:01:51.191485+00:00
-- url     : https://prove2.me/theorems/d972e371-0d36-5cff-87e6-8f1e535693f2
-- title:
--   Pen: frames cong
-- statement:
--   The Pen construction uses the frames cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiAtTransport.lean#L201-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiAtTransport.lean#L201-L232

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_Mem_Col2_PtExist_mat_mulVec
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Pen
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.Mem.ColAd Matrix
open GlobalTheory.Mem.Col2.PtExist (mat mat_mulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {n a b : ℕ}
  {hc : CMData F E} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Transport.Pen.frames_cong {P : HeightOneSpectrum (𝓞 E)} {k y : GL (Fin a) (AfE F E)} {k' y' : GL (Fin b) (AfE F E)}
    {f g : Sp E a ≃ₗ[E] Sp E a} {f' g' : Sp E b ≃ₗ[E] Sp E b}
    (hf : ∀ x, f x ∈ stdAt E a P ↔ x ∈ stdAt E a P) (hf' : ∀ x, f' x ∈ stdAt E b P ↔ x ∈ stdAt E b P)
    (c1 : Lt Valued.v (locM P k⁻¹ * ratM P f - 1)) (c2 : Lt Valued.v (locM P k'⁻¹ * ratM P f' - 1))
    (c3 : Lt Valued.v (locM P (y * k)⁻¹ * ratM P g - 1)) (c4 : Lt Valued.v (locM P (y' * k')⁻¹ * ratM P g' - 1))
    {x x₀ : HomE E a b} (hx : Lt Valued.v (locM P y'⁻¹ * homM P x * locM P y - homM P x₀)) :
    (Le Valued.v (homM P (inFr g g' x)) ↔ Le Valued.v (homM P (inFr f f' x₀))) ∧
      (Le Valued.v (homM P (inFr g g' x)) → Lt Valued.v (homM P (inFr g g' x) - homM P (inFr f f' x₀))) := by sorry
