-- Prove2me | Theorems.hex_ac.hex_bd.Thm_GlobalTheory_SeeSaw_TwLev_chr_inv_val
-- name    : GlobalTheory.SeeSaw.TwLev.chr_inv_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:31:35.525305+00:00
-- url     : https://prove2.me/theorems/acbd1d6f-e1e0-5ba8-876f-3e87fb85842a
-- title:
--   Tw Lev: chr inv val
-- statement:
--   The Tw Lev construction uses the chr inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedTupleReadingLevelCharacter.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedTupleReadingLevelCharacter.lean#L137-L145

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_48.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_03.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev
variable {X : Fields} {n : ℕ} {SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem GlobalTheory.SeeSaw.TwLev.chr_inv_val (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) (emb : X.K →+* ℂ) (h : Λ.grp) (c : Θ.grp) :
    emb ((Λ.chr h⁻¹ * Θ.chr c⁻¹ : X.Kˣ) : X.K) =
      (∏ w, (emb (((Λ w).lam ⟨h.1 w, h.2 w (Set.mem_univ w)⟩ : X.Kˣ) : X.K))⁻¹) *
        ∏ P, (emb (((Θ P).lam ⟨c.1 P, c.2 P (Set.mem_univ P)⟩ : X.Kˣ) : X.K))⁻¹ := by sorry
