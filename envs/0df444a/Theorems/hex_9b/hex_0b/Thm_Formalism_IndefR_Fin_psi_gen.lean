-- Prove2me | Theorems.hex_9b.hex_0b.Thm_Formalism_IndefR_Fin_psi_gen
-- name    : Formalism.IndefR.Fin.psi_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:59:43.794593+00:00
-- url     : https://prove2.me/theorems/9b0b775f-2e70-578d-b1c1-1e67bbfd2093
-- title:
--   Fin: psi gen
-- statement:
--   The Fin construction uses the psi gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PairingRankOneMemInverseDifferent.lean#L227-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PairingRankOneMemInverseDifferent.lean#L227-L242

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
open scoped Pointwise

theorem Formalism.IndefR.Fin.psi_gen (hψ : IsStdChar D ψ (-1)) (S T : HSp D) {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    {α α' : Af D.host.F} (hα : α ∈ intAf D.host.F) (hα' : α' ∈ intAf D.host.F)
    {c c' : D.host.E} (hc : c ∈ D.host.AA) (hc' : c' ∈ D.host.AA) {s s' : Fin S.rank → D.host.E} (hs : s ∈ ΛS)
    (hs' : s' ∈ ΛS) {t t' : Fin T.rank → D.host.E} (ht : t ∈ ΛT) (ht' : t' ∈ ΛT) :
    ψ (symplO S T (pairA D.host.F 0 α • ratW T S (rk1 S T c s t)) (pairA D.host.F 0 α' • ratW T S (rk1 S T c' s' t'))) = 1 := by sorry
