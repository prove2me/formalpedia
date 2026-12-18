-- Prove2me | Theorems.hex_cc.hex_c4.Thm_GlobalTheory_T_quasiCompact_quasiSeparated_over_base
-- name    : GlobalTheory.T.quasiCompact_quasiSeparated_over_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:39:28.706239+00:00
-- url     : https://prove2.me/theorems/ccc44988-b246-51fa-be1e-b19525e21b0b
-- title:
--   T: quasi Compact quasi Separated over base
-- statement:
--   The T construction uses the quasi Compact quasi Separated over base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuasiCompactQuasiSeparatedOverBaseStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuasiCompactQuasiSeparatedOverBaseStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuasiCompactQuasiSeparatedOverBase
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_95.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuasiCompactQuasiSeparatedOverBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quasiCompact_quasiSeparated_over_base : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X), π ≫ X.s = Z.s → QuasiCompact π ∧ QuasiSeparated π := by sorry
