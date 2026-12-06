-- Prove2me | Theorems.hex_71.hex_9a.Thm_P2M_GlobalTheory_ThK_AdaptEv_VacIso_hTens_add_left__49dc21a97307
-- name    : P2M_GlobalTheory_ThK_AdaptEv_VacIso_hTens_add_left__49dc21a97307
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:31:19.33241+00:00
-- url     : https://prove2.me/theorems/719ac56d-4dbe-573b-b619-c2b3da8d7ceb
-- title:
--   P2 M Global Theory Th K Adapt Ev Vac Iso h Tens add left  49dc21a97307: P2 M Global Theory Th K Adapt Ev Vac Iso h Tens add left  49dc21a97307
-- statement:
--   The P2 M Global Theory Th K Adapt Ev Vac Iso h Tens add left  49dc21a97307 construction uses the P2 M Global Theory Th K Adapt Ev Vac Iso h Tens add left  49dc21a97307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensAddRight.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensAddRight.lean#L23-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosHomApply
import Definitions.hex_8f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv GlobalTheory.ThK.AdaptEv.VacIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_AdaptEv_VacIso_hTens_add_left__49dc21a97307 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
    {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α A) (JB : Matrix β β A) (x x' y : Matrix α β A) :
    hTens c JA JB (x + x') y = hTens c JA JB x y + hTens c JA JB x' y := by sorry

alias «GlobalTheory».«ThK».«AdaptEv».«VacIso».«hTens_add_left'» := P2M_GlobalTheory_ThK_AdaptEv_VacIso_hTens_add_left__49dc21a97307
