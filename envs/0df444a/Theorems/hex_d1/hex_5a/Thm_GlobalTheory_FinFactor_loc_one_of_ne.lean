-- Prove2me | Theorems.hex_d1.hex_5a.Thm_GlobalTheory_FinFactor_loc_one_of_ne
-- name    : GlobalTheory.FinFactor.loc_one_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:40:33.353095+00:00
-- url     : https://prove2.me/theorems/d15a7325-1760-55db-9f44-b11867ad4b14
-- title:
--   Fin Factor: loc one of ne
-- statement:
--   The Fin Factor construction uses the loc one of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFiniteLocalApproxTheta.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFiniteLocalApproxTheta.lean#L47-L51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_b8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumFixedAlmostAllPlacesStatement
import Definitions.hex_e9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemMaximalCompactStatement
import Definitions.hex_86.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairLocalFinitePlacesProductStatement
import Definitions.hex_17.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntegralCompactInvariantStatement
import Definitions.hex_ef.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteLocalApproxTheta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FinFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
  {W : Spc F E d}

theorem GlobalTheory.FinFactor.loc_one_of_ne {v w : Pl F} (hwv : w ≠ v) {g : UA σ W.J} (hg : g ∈ UAt σ W (evFin F w)) : Loc v (mat g) 1 := by sorry
