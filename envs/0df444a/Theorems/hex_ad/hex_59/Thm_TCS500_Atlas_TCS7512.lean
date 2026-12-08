-- Prove2me | Theorems.hex_ad.hex_59.Thm_TCS500_Atlas_TCS7512
-- name    : TCS500.Atlas.TCS7512
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:33.619486+00:00
-- url     : https://prove2.me/theorems/ad59ea80-42b8-5a84-bc0d-948400e54eaa
-- title:
--   Dichotomy for consistent query answering under primary keys (TCS-7512)
-- statement:
--   For every fixed finite relational schema with one designated nonempty primary key for each relation, and every fixed Boolean conjunctive query $q$ over that schema, is the language $\operatorname{CERTAINTY}(q)$ either in deterministic polynomial time or coNP-complete under polynomial-time many-one reductions?
--
--   The input to this language is an explicitly represented finite database $D$, possibly violating its keys. It is accepted exactly when $q$ is true in every inclusion-maximal subdatabase of $D$ that satisfies the keys. Repeated occurrences of a relation in $q$, called self-joins, are allowed.
--
--   A schema lists relation names and their positive integer arities. Each relation has a fixed nonempty subset of its positions as its primary key. A database is a finite set of tuples for each relation, with values encoded as finite binary strings. A key is satisfied if any two tuples agreeing in all key positions also agree in every position. A subdatabase deletes tuples without inserting or changing values. A repair is such a subdatabase that satisfies all keys and cannot be enlarged by putting back any deleted tuple while still satisfying them. Thus, for each nonempty group of conflicting tuples with one key value, a repair chooses exactly one tuple; this is inclusion maximality, not an optimization over all possible edits.
--
--   A Boolean conjunctive query is a finite nonempty conjunction of relational atoms with all its variables existentially quantified; variables may repeat within and across atoms, and fixed constants are allowed. It contains no negation, disjunction, inequality, function symbol or aggregation. Truth means that some assignment of its variables makes every atom a stored tuple. Query and schema, including keys, are fixed separately for each language; only the database varies. Time is measured in the total bit length of its explicit encoding, with constants and polynomial degree allowed to depend on the fixed query/schema.
--
--   Use [P and coNP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np) and polynomial-time [many-one reductions](https://vaclavrozhon.github.io/atlas/definitions.html#reductions) for coNP-completeness. The two-case classification is for each fixed query. It requires neither an effective classifier taking the query as input nor a separation of P from coNP.
--
--   Give a complete Lean-checked proof or refutation of the stated proposition. Results for a restricted query family do not settle its universal scope. A conditional negative result must retain its unproved assumptions and is not an unconditional refutation.
-- source:
--   TCS-7512, Dichotomy for consistent query answering under primary keys, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7512. Diego Figueira; Anantha Padmanabha; Luc Segoufin; Cristina Sirangelo A Simple Algorithm for Consistent Query Answering Under Primary Keys, Abstract, introduction and definitions of primary keys, repairs and CERTAINTY(q). https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICDT.2023.24. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Databases.lean (TCS500.Full.D.keyDichotomy).

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

theorem TCS500.Atlas.TCS7512 :
    TCS500.Full.D.keyDichotomy := by sorry
