-- Prove2me | Theorems.hex_5a.hex_e5.Thm_GlobalTheory_EtC_PsiModel_fstH_face
-- name    : GlobalTheory.EtC.PsiModel.fstH_face
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:59.015324+00:00
-- url     : https://prove2.me/theorems/5ae55864-e2b7-5585-b58f-61c08d2b4b5c
-- title:
--   Psi Model: fst H face
-- statement:
--   The Psi Model construction uses the fst H face property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCochainMapOfFibreCocyclePairing.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCochainMapOfFibreCocyclePairing.lean#L51-L55

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_ba.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainMapOfFibreCocyclePairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PsiModel
variable {R : Type} [CommRing R]
variable {q N : ℕ}

theorem GlobalTheory.EtC.PsiModel.fstH_face {U V : Scheme.{0}} {p : ℕ} (y : Sx (sch.obj U ⨯ fibQ q N) (p + 1) V) (i : Fin (p + 2)) :
    fstH (Sx.face y i) = fstH y := by sorry
