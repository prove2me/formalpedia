-- Prove2me | Theorems.hex_bc.hex_cf.Thm_GlobalTheory_IdxHom_det_chg
-- name    : GlobalTheory.IdxHom.det_chg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:16:36.425326+00:00
-- url     : https://prove2.me/theorems/bccfc1eb-9a86-5bf6-91ba-f7c01c9c7c86
-- title:
--   Idx Hom: det chg
-- statement:
--   The Idx Hom construction uses the det chg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CrdSurjective.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CrdSurjective.lean#L58-L62

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_d9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexMulVec
import Definitions.hex_f4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CrdSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.IdxHom
open GlobalTheory.CharValCompare Matrix Kronecker
variable {E : Type} [Field E] {a b : ℕ}

theorem GlobalTheory.IdxHom.det_chg (g₁ g₂ : Sp E a ≃ₗ[E] Sp E a) (g₁' g₂' : Sp E b ≃ₗ[E] Sp E b) :
    (chg g₁ g₂ g₁' g₂').det = ((dt g₂)⁻¹ * dt g₁) ^ b * ((dt g₁')⁻¹ * dt g₂') ^ a := by sorry
