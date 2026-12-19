-- Prove2me | Theorems.hex_af.hex_cd.Thm_UpperTheory_Esk_HyperbolicSetupLemmas_fix_of
-- name    : UpperTheory.Esk.HyperbolicSetupLemmas.fix_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:48:20.569769+00:00
-- url     : https://prove2.me/theorems/afcdaabc-2a5e-5685-b160-5d2ca35d0d89
-- title:
--   Hyperbolic Setup Lemmas: fix of
-- statement:
--   The Hyperbolic Setup Lemmas construction uses the fix of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTermsSetupProof.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTermsSetupProof.lean#L64-L70

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_33.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_FixGlob
import Definitions.hex_51.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_ExChi
import Definitions.hex_5f.hex_8e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicTermsSetupProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_SG_Pf_InHHLeaf_fix_of
import Theorems.hex_13.hex_ed.Thm_Formalism_L2_SG_Pf_LatDictZ_Z3_fix_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicSetupLemmas
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.HyperbolicSetupLemmas.fix_of (k : InfinitePlace F → ℕ) (c : Pl F → ℕ) (ω : HChar F) (φ : TR.Sm F 2) (hφ : IsHolV k c ω φ) :
    φ ∈ Hi.fixd (TR.finRep F 2) (Kc c) := by sorry
