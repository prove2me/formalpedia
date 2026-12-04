-- Prove2me | Theorems.hex_6b.hex_12.Thm_GlobalTheory_KerDia_RhoDia_pointDeterminant_diamondOperator_invariant
-- name    : GlobalTheory.KerDia.RhoDia.pointDeterminant_diamondOperator_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:00:55.753932+00:00
-- url     : https://prove2.me/theorems/6b129bbd-6af8-5df0-8b26-2493a6e6fdc5
-- title:
--   Rho Dia: point Determinant diamond Operator invariant
-- statement:
--   The Rho Dia construction uses the point Determinant diamond Operator invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PointDeterminantDiamondOperatorInvariant.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PointDeterminantDiamondOperatorInvariant.lean#L12-L19

import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_c5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DecoratedLatticePointMoveDiamond
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PointDeterminantDiamondOperatorInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.RhoDia
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.KerDia.RhoDia.pointDeterminant_diamondOperator_invariant {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) {n : ℕ}
    {ST SG Q : Finset (HeightOneSpectrum (𝓞 H.E))} (p q : DecoF H.E n ST SG Q) (P : ST) (c : (𝓞 H.E ⧸ P.1.asIdeal)ˣ)
    (hd : q.deco = DecoSet.dia1 P c p.deco) (hfr : q.fr = p.fr) : detPt H SQ q = detPt H SQ p := by sorry
