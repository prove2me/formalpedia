-- Prove2me | Theorems.hex_87.hex_aa.Thm_GlobalTheory_Mem_Col2_ChartLevel_val_lt_of_redM
-- name    : GlobalTheory.Mem.Col2.ChartLevel.val_lt_of_redM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:55.140185+00:00
-- url     : https://prove2.me/theorems/87aaaee3-1ab6-5310-a23f-4c32791cf67d
-- title:
--   Chart Level: val lt of red M
-- statement:
--   The Chart Level construction uses the val lt of red M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L41-L52

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChartLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.UG.P Formalism.L2.Forms Matrix
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.Mem.Col2.ChartLevel.val_lt_of_redM {X : Matrix (Fin n) (Fin n) (v.adicCompletion F)} (hX : ∀ a b, X a b ∈ v.adicCompletionIntegers F)
    (h : redM F v X = 1) (a b : Fin n) : Valued.v ((X - 1) a b) < 1 := by sorry
