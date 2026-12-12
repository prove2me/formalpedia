-- Prove2me | Theorems.hex_7b.hex_46.Thm_GlobalTheory_CompanLatAd_mem_latS_sup_smul_iff
-- name    : GlobalTheory.CompanLatAd.mem_latS_sup_smul_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:29:52.327239+00:00
-- url     : https://prove2.me/theorems/7b462a88-c7e8-5a70-93a3-75b27ef46e10
-- title:
--   Compan Lat Ad: mem lat S sup smul iff
-- statement:
--   The Compan Lat Ad construction uses the mem lat S sup smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionLatticeAdelicLatticeLocalizationEq.lean#L76-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionLatticeAdelicLatticeLocalizationEq.lean#L76-L131

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledLatticeVectorMemDualBaseLatticeCompletion
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeAdelicLatticeLocalizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanLatAd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanLatAd.mem_latS_sup_smul_iff (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (M N : Submodule (𝓞 E) (Fin n → E)) (a : 𝓞 E)
    (z : Fin n → E ⊗[F] v.adicCompletion F) :
    z ∈ latS (F := F) (v.adicCompletion F) (intV E v) (M ⊔ Ideal.span {a} • N) ↔
      ∃ m ∈ latS (F := F) (v.adicCompletion F) (intV E v) M, ∃ w ∈ latS (F := F) (v.adicCompletion F) (intV E v) N,
        z = m + inclE (F := F) (v.adicCompletion F) (a : E) • w := by sorry
