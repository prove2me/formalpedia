-- Prove2me | Theorems.hex_4d.hex_ca.Thm_QStab_Cert_Pair_good_M8c1
-- name    : QStab.Cert.Pair.good_M8c1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-17T22:03:27.210352+00:00
-- url     : https://prove2.me/theorems/4dca7241-fca0-5e95-8007-80dbe5b4f2e0
-- title:
--   Subtree positivity certificate, case 1 of Stage B cell 8
-- statement:
--   Subtree positivity certificate for case 1 of Stage B cell 8.  Let $q = \texttt{cqB}\,8$ be the cell record of Stage B cell 8 and let $\texttt{rootB12}\,8$ (respectively $\texttt{rootB3}\,8$) be the closed real box of the root box of that cell for cases 1 and 2 (respectively case 3).  The fact asserted is that the case-$1$ evaluator $\texttt{evB1}$ evaluated at $q$ is positive on that box: both of its two expressions are strictly positive at every point of the box.
--
--   Upstream this is the theorem $\texttt{good\\_M8c1}$ in $\texttt{QStab/Cert/Pair/Glue/M8.lean}$, assembled from the kernel-checked subtree theorems of $\texttt{QStab/Cert/Pair/Data/M8c1\_*}$ by $\texttt{checkTree\_sound}$ (soundness of the leaf test and coverage of every split) and $\texttt{good\_of\_halves}$.  It is the intermediate fact from which the per-cell certificate $\texttt{pairBoxCert\_M8} : \mathrm{PairBoxCert}(\mathrm{cell}\,8)$ is obtained by $\texttt{pairBoxCert\_of\_good}$.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/HEAD/browse/QStab/Cert/Pair/Glue/M8.lean

import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction
import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem QStab.Cert.Pair.good_M8c1 : Good (evB1 (cqB 8)) (rootB12 8) := by sorry
