-- Prove2me | Theorems.hex_d2.hex_67.Thm_GlobalTheory_ConeSupp_stab_compact
-- name    : GlobalTheory.ConeSupp.stab_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:33.366554+00:00
-- url     : https://prove2.me/theorems/d267081e-45e2-59d4-962f-5400b456284e
-- title:
--   Cone Supp: stab compact
-- statement:
--   The Cone Supp construction uses the stab compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenStabilizerIntegral.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenStabilizerIntegral.lean#L109-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_5e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBlockVanishingStatement
import Definitions.hex_73.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSchrodingerLocallyTrivialStatement
import Definitions.hex_fe.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnitarySchrodingerInvarianceStatement
import Definitions.hex_65.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeSupp

theorem GlobalTheory.ConeSupp.stab_compact {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n : ℕ} (X : Spc F E n) (r s : ℕ) (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (K : Subgroup (UA σ X.J))
    (hK : IsStab B K) : IsCompact (K : Set (UA σ X.J)) := by sorry
