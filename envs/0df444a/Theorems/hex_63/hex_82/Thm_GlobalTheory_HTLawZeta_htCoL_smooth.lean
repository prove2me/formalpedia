-- Prove2me | Theorems.hex_63.hex_82.Thm_GlobalTheory_HTLawZeta_htCoL_smooth
-- name    : GlobalTheory.HTLawZeta.htCoL_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T19:13:56.521874+00:00
-- url     : https://prove2.me/theorems/6382d525-3736-5b7b-bc49-6df3e0eb4425
-- title:
--   HTLaw Zeta: ht Co L smooth
-- statement:
--   The HTLaw Zeta construction uses the ht Co L smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumTranslate.lean#L55-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumTranslate.lean#L55-L72

import Mathlib
import Definitions.hex_1e.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaSystemFixedExponent
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleHodgeTateZetaClassParams
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_e7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamF
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFR2
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ChiProj
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_1c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLPowLe
import Definitions.hex_90.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UntwistedRepresentationOrdinaryTriangularShape
import Definitions.hex_53.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShCocQuotCoord
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KumValSubMem
import Definitions.hex_96.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetMuModelSmoothedSb
import Definitions.hex_00.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumTranslate
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4
open scoped Matrix MatrixGroups
open GlobalTheory GlobalTheory.HTLawZeta
open GlobalTheory.KummerEisensteinGalois GlobalTheory.LambdaValuationPowers
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.HTLawZeta.htCoL_smooth {A : ValuationSubring Ω} {c : Coef l} {j : Ω →+* Qbar l} {Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l}
    {m a : ℕ} {y : (ZMod (l ^ m))ˣ} {h h' : Qbar l} (u : ∀ r : ℕ, (ZMod (l ^ r))ˣ) (d : ℕ) (H : HTCoL A c j Z m a y h)
    (H' : HTCoL A c j Z m a (y * u m) h') :
    HTCoL A c j (fun r s y' => Z r s y' - (d : Qbar l) * Z r s (y' * u r)) m a y (h - (d : Qbar l) * h') := by sorry
