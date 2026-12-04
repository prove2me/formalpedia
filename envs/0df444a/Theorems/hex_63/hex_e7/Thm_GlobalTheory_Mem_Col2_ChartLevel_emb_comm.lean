-- Prove2me | Theorems.hex_63.hex_e7.Thm_GlobalTheory_Mem_Col2_ChartLevel_emb_comm
-- name    : GlobalTheory.Mem.Col2.ChartLevel.emb_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:18:25.959084+00:00
-- url     : https://prove2.me/theorems/63e742dc-a6a0-59c7-8316-137252aa0c08
-- title:
--   Chart Level: emb comm
-- statement:
--   The Chart Level construction uses the emb comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L407-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValLtOfRedM.lean#L407-L413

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Chr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {gp : Fin 2 → ℕ}
variable [StarRing E] {hc : CMData F E} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.ChartLevel.emb_comm {v : HeightOneSpectrum (𝓞 F)} (x : GL (Fin n) (E ⊗[F] v.adicCompletion F)) {k : GL (Fin n) (AfE F E)}
    (hk : bc (prV (E := E) v) k = 1) : emb v x * k = k * emb v x := by sorry
