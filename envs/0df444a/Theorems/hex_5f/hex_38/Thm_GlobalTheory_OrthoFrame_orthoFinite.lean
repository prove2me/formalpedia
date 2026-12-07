-- Prove2me | Theorems.hex_5f.hex_38.Thm_GlobalTheory_OrthoFrame_orthoFinite
-- name    : GlobalTheory.OrthoFrame.orthoFinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:50:20.472369+00:00
-- url     : https://prove2.me/theorems/5f38bb08-6192-57af-b52b-df7e93718a0e
-- title:
--   Ortho Frame: ortho Finite
-- statement:
--   The Ortho Frame construction uses the ortho Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeBasisModN.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeBasisModN.lean#L27-L31

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftBasisModN
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModN
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.OrthoFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.OrthoFrame.orthoFinite (R : Type) [CommRing R] [Finite R] (s : R →+* R) (hs : ∀ x, s (s x) = x)
    (hτ : ∃ τ : R, τ + s τ = 1) (hn : ∀ u : R, IsUnit u → s u = u → ∃ x : R, s x * x = u)
    (n : ℕ) (Q : Matrix (Fin n) (Fin n) R) (hQ : (Q.map s).transpose = Q) (hu : IsUnit Q) :
    ∃ a : GL (Fin n) R, (a.1.map s).transpose * Q * a.1 = 1 := by sorry
