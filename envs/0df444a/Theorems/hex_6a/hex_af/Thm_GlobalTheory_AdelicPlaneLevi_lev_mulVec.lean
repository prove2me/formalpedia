-- Prove2me | Theorems.hex_6a.hex_af.Thm_GlobalTheory_AdelicPlaneLevi_lev_mulVec
-- name    : GlobalTheory.AdelicPlaneLevi.lev_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:42:13.042353+00:00
-- url     : https://prove2.me/theorems/6aafbbe9-81c8-55ed-bb1e-0a02cd874417
-- title:
--   Adelic Plane Levi: lev mul Vec
-- statement:
--   The Adelic Plane Levi construction uses the lev mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementTorusPart.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementTorusPart.lean#L75-L79

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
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
open GlobalTheory GlobalTheory.AdelicPlaneLevi
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.AdelicPlaneLevi.lev_mulVec (x y : Fin n → R) (t s : R) (u : Fin n → R) :
    lev c J x y t s *ᵥ u = u + ((t - 1) * fR c J u y) • x - ((s - 1) * fR c J u x) • y := by sorry
