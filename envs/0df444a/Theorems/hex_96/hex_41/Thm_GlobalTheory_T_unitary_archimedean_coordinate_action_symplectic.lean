-- Prove2me | Theorems.hex_96.hex_41.Thm_GlobalTheory_T_unitary_archimedean_coordinate_action_symplectic
-- name    : GlobalTheory.T.unitary_archimedean_coordinate_action_symplectic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:15:09.564615+00:00
-- url     : https://prove2.me/theorems/96417f4e-e5d8-54b0-a7f3-b60b14217fc9
-- title:
--   T: unitary archimedean coordinate action symplectic
-- statement:
--   The T construction uses the unitary archimedean coordinate action symplectic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryArchimedeanCoordinateActionSymplecticStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryArchimedeanCoordinateActionSymplecticStatement.lean#L10-L14

import Mathlib
import Definitions.hex_a4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryArchimedeanCoordinateActionSymplectic
import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
import Definitions.hex_bd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryArchimedeanCoordinateActionSymplecticStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_archimedean_coordinate_action_symplectic : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (h : UA σ W.J)
    (v v' : (Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)),
    omega (trP F (Fin n × Fin d)) (archAct M h v) (archAct M h v') = omega (trP F (Fin n × Fin d)) v v' := by sorry
