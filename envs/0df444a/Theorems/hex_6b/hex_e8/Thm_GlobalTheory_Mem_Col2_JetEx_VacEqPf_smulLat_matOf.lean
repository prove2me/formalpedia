-- Prove2me | Theorems.hex_6b.hex_e8.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_smulLat_matOf
-- name    : GlobalTheory.Mem.Col2.JetEx.VacEqPf.smulLat_matOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:05:21.502337+00:00
-- url     : https://prove2.me/theorems/6be82d08-be1e-534c-ab45-b094f29c5e38
-- title:
--   Vac Eq Pf: smul Lat mat Of
-- statement:
--   The Vac Eq Pf construction uses the smul Lat mat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L163-L172

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetEx GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)

theorem GlobalTheory.Mem.Col2.JetEx.VacEqPf.smulLat_matOf {n : ℕ} (γ : Sp X.E n ≃ₗ[X.E] Sp X.E n) (N : Submodule (𝓞 X.E) (Sp X.E n)) :
    (letI := D.host.cmStar; SDLat.smulLat (matOf s γ) (s.lat N)) = s.lat (gmap γ N) := by sorry
