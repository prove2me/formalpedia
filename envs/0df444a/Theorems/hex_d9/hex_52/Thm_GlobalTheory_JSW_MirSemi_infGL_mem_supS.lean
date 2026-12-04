-- Prove2me | Theorems.hex_d9.hex_52.Thm_GlobalTheory_JSW_MirSemi_infGL_mem_supS
-- name    : GlobalTheory.JSW.MirSemi.infGL_mem_supS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:14.522483+00:00
-- url     : https://prove2.me/theorems/d952ed3f-9861-5b03-bd65-0a5aef3d19df
-- title:
--   Mir Semi: inf GL mem sup S
-- statement:
--   The Mir Semi construction uses the inf GL mem sup S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalSpanRightInvariantOfTrivialInfinityFins.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalSpanRightInvariantOfTrivialInfinityFins.lean#L9-L15

import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_b5.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGLComplementarySupportsCommuteStatement
import Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiLocalSpanRightInvariantOfTrivialInfinityFins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi

theorem GlobalTheory.JSW.MirSemi.infGL_mem_supS {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 E))) (y : GL (Fin a) (Cinf E)) : infGL E a y ∈ GlobalTheory.JSW.supS E a S := by sorry
