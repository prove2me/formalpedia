-- Prove2me | Theorems.hex_cc.hex_04.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_symm_single
-- name    : GlobalTheory.Mem.Col2.JetEx.VacEqPf.symm_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:34:13.910314+00:00
-- url     : https://prove2.me/theorems/cc046e2b-f1ee-5873-b726-7174b5e2334d
-- title:
--   Vac Eq Pf: symm single
-- statement:
--   The Vac Eq Pf construction uses the symm single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L174-L179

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

theorem GlobalTheory.Mem.Col2.JetEx.VacEqPf.symm_single {n : ℕ} (γ : UF X.E n) (i k : Fin n) :
    γ.1.symm (Pi.single k 1) i = star (γ.1 (Pi.single i 1) k) := by sorry
