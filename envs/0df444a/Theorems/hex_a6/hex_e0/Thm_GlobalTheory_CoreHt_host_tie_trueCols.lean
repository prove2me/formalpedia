-- Prove2me | Theorems.hex_a6.hex_e0.Thm_GlobalTheory_CoreHt_host_tie_trueCols
-- name    : GlobalTheory.CoreHt.host_tie_trueCols
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:54:02.630481+00:00
-- url     : https://prove2.me/theorems/a6e0756d-7520-5afc-a6bf-ca0cb4f4e6ac
-- title:
--   Core Ht: host tie true Cols
-- statement:
--   The Core Ht construction uses the host tie true Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HostTieTrueCols.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HostTieTrueCols.lean#L11-L18

import Mathlib
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
import Definitions.hex_7f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HostFieldsPrimesTies
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_63.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HostTieTrueCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.CoreHt

theorem GlobalTheory.CoreHt.host_tie_trueCols : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (h : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l)) (L : SizeData₂ (I.rec7 l Z)), GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.HostTie (numDatumOfParameters (I.rec7 l Z) L) (seamOf B (I.cols l) Z.W Z.V Z.S Z.N Z.G) (B.primes X) := by sorry
