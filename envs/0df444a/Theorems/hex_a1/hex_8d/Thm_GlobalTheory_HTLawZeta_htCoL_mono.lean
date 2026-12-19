-- Prove2me | Theorems.hex_a1.hex_8d.Thm_GlobalTheory_HTLawZeta_htCoL_mono
-- name    : GlobalTheory.HTLawZeta.htCoL_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T19:11:55.61836+00:00
-- url     : https://prove2.me/theorems/a18d1e53-4910-5543-9cf6-f7948ce6a73f
-- title:
--   HTLaw Zeta: ht Co L mono
-- statement:
--   The HTLaw Zeta construction uses the ht Co L mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLPowLe.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLPowLe.lean#L46-L65

import Mathlib
import Definitions.hex_1e.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaSystemFixedExponent
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleHodgeTateZetaClassParams
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_e7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamF
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_48.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HtCoLOfEq
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPrimitiveRootEOmLevel
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HtPresNu7MonoLoss
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece
import Definitions.hex_ae.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HtCoLSum
import Definitions.hex_d1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MapOneDirichlet
import Definitions.hex_1c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLPowLe
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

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

theorem GlobalTheory.HTLawZeta.htCoL_mono {A : ValuationSubring Ω} {c : Coef l} {j : Ω →+* Qbar l} {Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l}
    {m a b : ℕ} {y : (ZMod (l ^ m))ˣ} {h : Qbar l} (H : HTCoL A c j Z m a y h) (hab : a ≤ b) : HTCoL A c j Z m b y h := by sorry
