-- Prove2me | Theorems.hex_c8.hex_f9.Thm_GlobalTheory_kernel_datum_of_hecke_character_values
-- name    : GlobalTheory.kernel_datum_of_hecke_character_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:26:48.20517+00:00
-- url     : https://prove2.me/theorems/c8f98331-c2c8-5bdc-9e3c-fff59a38c854
-- title:
--   Global Theory: kernel datum of hecke character values
-- statement:
--   The Global Theory construction uses the kernel datum of hecke character values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumPeriodLatticeIdealFgOfHeckeCharacters.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumPeriodLatticeIdealFgOfHeckeCharacters.lean#L17-L36

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_cf.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumPeriodIdealFgAndSelfDualStatement
import Definitions.hex_bd.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryDataStatement
import Definitions.hex_b9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrecedingStepDatumIntegralAwayFromLevelsStatement
import Definitions.hex_02.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDataIntegralAwayFromLevelsStatement
import Definitions.hex_3a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumPeriodLatticeIdealFgOfHeckeCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory

theorem GlobalTheory.kernel_datum_of_hecke_character_values : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), (∀ j, ∃ e, Formalism.L2.Col.IsMu0 t.Ch t.seam.σ₀ e j (t.glob.mu0 j)) → (∀ (j : Fin D.R.m) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 t.X.E)), (∀ i, ((t.Pr.g i : ℕ) : 𝓞 t.X.E) ∉ v.asIdeal) → t.seam.σ₀ (t.Ch.muVal j v : t.X.K) = (((t.glob.mu0 j).val v : ℂˣ) : ℂ)) → (∀ μ k, D.host.g k ∉ Y.Qp μ) → t.Hyp0 := by sorry
