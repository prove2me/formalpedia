-- Prove2me | Theorems.hex_ca.hex_d7.Thm_GlobalTheory_LatExt_formBC
-- name    : GlobalTheory.LatExt.formBC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:48:00.66165+00:00
-- url     : https://prove2.me/theorems/cad7a33a-4e93-43d5-8500-58dc2f4350b4
-- title:
--   Lat Ext: form BC
-- statement:
--   The Lat Ext construction uses the form BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeBaseChange.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeBaseChange.lean#L43-L49

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_75.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyBaseChangeExistsStatement
import Definitions.hex_ed.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFrameBaseChangeStatement
import Definitions.hex_a5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameLatticeIndexBaseChangePowStatement
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineLatticeBaseChangeStatement
import Definitions.hex_a7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatExt
open Module

theorem GlobalTheory.LatExt.formBC : ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (m : ℕ)
    (h : HermFam K (Fin m → K)) (h' : HermFam K' (Fin m → K')), IsBC h h' → ∀ (σ : K' →+* ℂ) (x y : Fin m → K),
    h'.form σ (fun i => algebraMap K K' (x i)) (fun i => algebraMap K K' (y i)) = h.form (σ.comp (algebraMap K K')) x y := by sorry
