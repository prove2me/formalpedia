-- Prove2me | Theorems.hex_48.hex_ca.Thm_GlobalTheory_T_adelicIsometry_transport_unique_mod_stabilizer
-- name    : GlobalTheory.T.adelicIsometry_transport_unique_mod_stabilizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:24:23.184871+00:00
-- url     : https://prove2.me/theorems/48cac982-0d5a-5a46-ba9a-7c67cf26a00c
-- title:
--   T: adelic Isometry transport unique mod stabilizer
-- statement:
--   The T construction uses the adelic Isometry transport unique mod stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicIsometryTransportUniqueModStabilizerStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicIsometryTransportUniqueModStabilizerStatement.lean#L12-L13

import Mathlib
import Definitions.hex_60.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometryTransportUniqueModStabilizer
import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_c2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometryTransportUniqueModStabilizerStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicIsometry_transport_unique_mod_stabilizer : ∀ (D : D7) (W Y : HSp D) (L : Lat W) (Λ : Lat Y) (S : Finset (Pl D.host.E)), IsSplitSet S → ∀ (n : ℕ) (be : Pl D.host.E → Matrix (Fin W.rank) (Fin n) (EAf D)) (be' : Pl D.host.E → Matrix (Fin Y.rank) (Fin n) (EAf D)), Submodule.IsLattice D.host.E L → (∀ w ∈ S, IsBasisAt W w L (be w)) → ∀ x, IsTransport W Y L Λ S be be' x → ∀ x', IsTransport W Y L Λ S be be' x' ↔ ∃ k, InStabAway W L S k ∧ x' = HMul.hMul x (k.1 : Matrix (Fin W.rank) (Fin W.rank) (EAf D)) := by sorry
