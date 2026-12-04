-- Prove2me | Theorems.hex_7f.hex_f4.Thm_GlobalTheory_InertLocBasis_exists_basis_of_fg
-- name    : GlobalTheory.InertLocBasis.exists_basis_of_fg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:52:20.855871+00:00
-- url     : https://prove2.me/theorems/7ff4ec8b-df2d-50a4-9e8a-9c120b0abe32
-- title:
--   Inert Loc Basis: exists basis of fg
-- statement:
--   The Inert Loc Basis construction uses the exists basis of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameAdelicLatticeAtFinitePlaceOfInert.lean#L25-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameAdelicLatticeAtFinitePlaceOfInert.lean#L25-L85

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameAdelicLatticeAtFinitePlaceOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertLocBasis
open GlobalTheory.InertSph
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
attribute [local instance] GlobalTheory.InertLocBasis.valRing
attribute [local instance] GlobalTheory.InertLocBasis.fracRing

theorem GlobalTheory.InertLocBasis.exists_basis_of_fg {n : ℕ} (M : Submodule (Formalism.UG.intL L) (Fin n → L)) (hfg : M.FG)
    (hsp : Submodule.span L (M : Set (Fin n → L)) = ⊤) :
    ∃ P : GL (Fin n) L, ∀ x : Fin n → L,
      (∀ i, x i ∈ Formalism.UG.intL L) ↔ (P : Matrix (Fin n) (Fin n) L) *ᵥ x ∈ M := by sorry
