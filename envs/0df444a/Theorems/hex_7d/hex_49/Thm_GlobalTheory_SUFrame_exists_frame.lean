-- Prove2me | Theorems.hex_7d.hex_49.Thm_GlobalTheory_SUFrame_exists_frame
-- name    : GlobalTheory.SUFrame.exists_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:29.287108+00:00
-- url     : https://prove2.me/theorems/7d497af0-bd3d-5275-8027-71d259970790
-- title:
--   SUFrame: exists frame
-- statement:
--   The SUFrame construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L29-L43

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_bd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPowerStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfieldStatement
import Definitions.hex_91.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGoodFormAtPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.SUFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.SUFrame.exists_frame (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ P : GL (Fin n) E,
      (∀ j, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ (algebraMap F E s • fun i => (P : Matrix (Fin n) (Fin n) E) i j) ∈ L) ∧
      (∀ x ∈ L, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧
        algebraMap F E s • ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ x ∈ GlobalTheory.AdelicU.stdLattice E n) ∧
      ∀ y : Fin n → Fv F v ⊗[F] E, (∀ i, y i ∈ intA (E := E) v) ↔
        ((Formalism.UG.bc (inclR (Fv F v)) P : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) _) *ᵥ y ∈
          GlobalTheory.TamCnt.compLat v (L : Set (Fin n → E)) := by sorry
