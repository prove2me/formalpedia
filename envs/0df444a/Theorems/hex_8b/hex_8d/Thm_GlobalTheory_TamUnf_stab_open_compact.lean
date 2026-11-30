-- Prove2me | Theorems.hex_8b.hex_8d.Thm_GlobalTheory_TamUnf_stab_open_compact
-- name    : GlobalTheory.TamUnf.stab_open_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:10:19.60419+00:00
-- url     : https://prove2.me/theorems/8b8d81fd-0d2e-5d9b-98c2-f708b748c4a7
-- title:
--   Tam Unf: stab open compact
-- statement:
--   The Tam Unf construction uses the stab open compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryTamagawaMeasure.lean#L23-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryTamagawaMeasure.lean#L23-L55

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_89.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealizationStatement
import Definitions.hex_5b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrixStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSpecialUnitaryMemStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitaryStatement
import Definitions.hex_f3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHatStatement
import Definitions.hex_cd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal Pointwise
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamUnf
open scoped GlobalTheory.GaugeEx

theorem GlobalTheory.TamUnf.stab_open_compact : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Λ : Submodule (𝓞 E) (Fin r → E)), Λ.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ →
    IsOpen {k : finSU (IsCMField.complexConj E).toAlgHom Gᵀ | GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) (Λ : Set (Fin r → E))
      ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
        GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
        Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E))} ∧
    IsCompact {k : finSU (IsCMField.complexConj E).toAlgHom Gᵀ | GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) (Λ : Set (Fin r → E))
      ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
        GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
        Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E))} := by sorry
