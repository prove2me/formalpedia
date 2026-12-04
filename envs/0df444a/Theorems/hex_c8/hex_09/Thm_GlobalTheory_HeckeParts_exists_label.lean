-- Prove2me | Theorems.hex_c8.hex_09.Thm_GlobalTheory_HeckeParts_exists_label
-- name    : GlobalTheory.HeckeParts.exists_label
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:41:10.836158+00:00
-- url     : https://prove2.me/theorems/c809b891-5aee-5903-9b30-25e53321658a
-- title:
--   Hecke Parts: exists label
-- statement:
--   The Hecke Parts construction uses the exists label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankWeightComponentEq.lean#L330-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankWeightComponentEq.lean#L330-L348

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEltInvDivAtSplitLab
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem
open Formalism.IndefR.Bridge (IsDC SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeParts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
  {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V S}
variable {β : GL (Fin V.rank) (EAf D)} {r t : ℕ} {hr : r ≤ V.rank} {Pg : Finset (Pl D.host.E)}
  {χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
variable {Pl0 : Type} {ok : Set Pl0} {pl : Pl0 → Pl D.host.E} {q : Pl0 → ℕ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}

theorem GlobalTheory.HeckeParts.exists_label (hg : GoodPl V β Pg ok pl q Sb) {c : Sys D} {T : MMap M}
    (hT : T ∈ partFull θ M (levS V β (datY _ r t 0 hr Pg ∅ (LevelP.triv Pg r ℂ) χ ξ Frm.B))
      (levChi V β (datY _ r t 0 hr Pg ∅ (LevelP.triv Pg r ℂ) χ ξ Frm.B)) Sb c) (hT0 : T ≠ 0) {ι : Type}
    {Sg : ι → Pl0 → ℂ[X]}
    (hs : T ∈ ⨆ p, hPart M (levG V β (datY _ r t 0 hr Pg ∅ (LevelP.triv Pg r ℂ) χ ξ Frm.B)) ok pl q (Sg p)) :
    ∃ p, ∀ P ∈ ok, ∀ k, k ≤ V.rank →
      (Formalism.L2.Col.heckePolyOf V.rank (q P) (fun k => c (pl P) (splitLab V.rank k))).coeff k = (Sg p P).coeff k := by sorry
